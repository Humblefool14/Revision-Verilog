// sysfs_util.cpp
#include "sysfs_util.h"

#include <dirent.h>
#include <limits.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>

namespace hwio {
namespace sysfs {

static std::string g_root = "/sys";

void setRoot(const std::string& root) { g_root = root; }
const std::string& root() { return g_root; }

std::string trim(const std::string& s) {
    size_t b = s.find_first_not_of(" \t\r\n");
    if (b == std::string::npos) return "";
    size_t e = s.find_last_not_of(" \t\r\n");
    return s.substr(b, e - b + 1);
}

std::string readAttr(const std::string& path) {
    std::ifstream f(path.c_str());
    if (!f.is_open()) return "";
    std::string line;
    std::getline(f, line);
    return trim(line);
}

std::vector<std::string> readLines(const std::string& path) {
    std::vector<std::string> out;
    std::ifstream f(path.c_str());
    std::string line;
    while (std::getline(f, line)) out.push_back(trim(line));
    return out;
}

bool exists(const std::string& path) {
    struct stat st;
    return stat(path.c_str(), &st) == 0;
}

bool isRealDir(const std::string& path) {
    struct stat st;
    return lstat(path.c_str(), &st) == 0 && S_ISDIR(st.st_mode);
}

std::vector<std::string> listDir(const std::string& path) {
    std::vector<std::string> out;
    DIR* d = opendir(path.c_str());
    if (!d) return out;
    struct dirent* e;
    while ((e = readdir(d)) != NULL) {
        if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
        out.push_back(e->d_name);
    }
    closedir(d);
    std::sort(out.begin(), out.end());
    return out;
}

std::string linkBase(const std::string& path) {
    char buf[PATH_MAX];
    ssize_t n = readlink(path.c_str(), buf, sizeof(buf) - 1);
    if (n <= 0) return "";
    buf[n] = '\0';
    std::string s(buf);
    size_t p = s.find_last_of('/');
    return p == std::string::npos ? s : s.substr(p + 1);
}

bool startsWith(const std::string& s, const std::string& p) {
    return s.compare(0, p.size(), p) == 0;
}

bool containsCI(const std::string& hay, const std::string& needle) {
    std::string a(hay), b(needle);
    for (size_t i = 0; i < a.size(); ++i) a[i] = (char)toupper((unsigned char)a[i]);
    for (size_t i = 0; i < b.size(); ++i) b[i] = (char)toupper((unsigned char)b[i]);
    return a.find(b) != std::string::npos;
}

uint64_t hexVal(const std::string& s, uint64_t def) {
    if (s.empty()) return def;
    char* end = NULL;
    unsigned long long v = strtoull(s.c_str(), &end, 16);
    return end == s.c_str() ? def : (uint64_t)v;
}

long decVal(const std::string& s, long def) {
    if (s.empty()) return def;
    char* end = NULL;
    long v = strtol(s.c_str(), &end, 10);
    return end == s.c_str() ? def : v;
}

std::string hex(uint64_t v, int digits) {
    char b[32];
    snprintf(b, sizeof(b), "%0*llx", digits, (unsigned long long)v);
    return b;
}

std::string sizeStr(uint64_t n) {
    const char* u[] = {"B", "KB", "MB", "GB", "TB"};
    int i = 0;
    while (n >= 1024 && (n % 1024) == 0 && i < 4) { n /= 1024; ++i; }
    char b[32];
    snprintf(b, sizeof(b), "%llu %s", (unsigned long long)n, u[i]);
    return b;
}

}  // namespace sysfs
}  // namespace hwio
